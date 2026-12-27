(* BSIM7_4855.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=580415533150 ops=32628915 p=12 *)
Lemma bsim_4855_00 : halts (TM_from_str "1RB1LE_1LC0RE_1RA0LD_1LA0LA_1LF1RG_0RG0LE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32628931). vm_cast_no_check (eq_refl (Some true)). Qed.
