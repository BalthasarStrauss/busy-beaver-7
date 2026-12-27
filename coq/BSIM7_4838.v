(* BSIM7_4838.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46280044274478 ops=30562707 p=10 *)
Lemma bsim_4838_00 : halts (TM_from_str "1RB1RD_0RC1RA_1RD1RB_1LE0RE_1RG0LF_0LA1LF_---0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30562723). vm_cast_no_check (eq_refl (Some true)). Qed.
