(* BSIM7_2582.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2582) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56173794181005 ops=27076257 p=12 *)
Lemma bsim_2582_00 : halts (TM_from_str "1RB1LG_1LC1RA_1LE0LD_0LB0LA_0LF---_1RD1LD_0RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27076273). vm_cast_no_check (eq_refl (Some true)). Qed.
