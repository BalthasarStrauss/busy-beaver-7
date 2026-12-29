(* BSIM7_15447.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15447) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6904093466444 ops=26548326 p=4 *)
Lemma bsim_15447_00 : halts (TM_from_str "1RB1RG_0RC0RD_0LD1LE_1RE0LF_1LF0RA_1LD0LE_1RB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 26548342). vm_cast_no_check (eq_refl (Some true)). Qed.
