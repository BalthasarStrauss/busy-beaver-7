(* BSIM7_10868.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10868) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78206176489162 ops=45682785 p=12 *)
Lemma bsim_10868_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1LD0LF_1RA0LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45682801). vm_cast_no_check (eq_refl (Some true)). Qed.
