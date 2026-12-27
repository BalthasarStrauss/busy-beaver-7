(* BSIM7_2129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42063174031 ops=30184845 p=3 *)
Lemma bsim_2129_00 : halts (TM_from_str "1RB0RA_0LB1RC_1RD0LF_1LE0LA_0LG1LF_1LC1LD_1RC---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 30184861). vm_cast_no_check (eq_refl (Some true)). Qed.
