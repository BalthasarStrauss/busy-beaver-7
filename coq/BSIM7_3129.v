(* BSIM7_3129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110565859967 ops=37606961 p=12 *)
Lemma bsim_3129_00 : halts (TM_from_str "1RB1LD_1RC0RC_0RD1RA_1LE0LA_0LF---_1LG1LF_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37606977). vm_cast_no_check (eq_refl (Some true)). Qed.
