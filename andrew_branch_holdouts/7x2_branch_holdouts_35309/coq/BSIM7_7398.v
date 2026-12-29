(* BSIM7_7398.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7398) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=597283524427193 ops=305969681 p=8 *)
Lemma bsim_7398_00 : halts (TM_from_str "1RB0LE_0RC0RA_0RD0RG_1LE0LF_1LA0LD_1LD1RB_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 305969697). vm_cast_no_check (eq_refl (Some true)). Qed.
