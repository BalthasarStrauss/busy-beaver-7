(* BSIM7_8639.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8639) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36160866168000 ops=36577000 p=12 *)
Lemma bsim_8639_00 : halts (TM_from_str "1RB1RG_0RC0RA_0RD1RB_1LD0RE_0LA0LF_1LE0LD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36577016). vm_cast_no_check (eq_refl (Some true)). Qed.
