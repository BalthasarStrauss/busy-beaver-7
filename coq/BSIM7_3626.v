(* BSIM7_3626.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3626) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=574345336914664 ops=39842981 p=12 *)
Lemma bsim_3626_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD0RC_1LG0LE_---1LA_0LD1RF_0LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39842997). vm_cast_no_check (eq_refl (Some true)). Qed.
