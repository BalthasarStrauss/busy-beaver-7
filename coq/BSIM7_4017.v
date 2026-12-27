(* BSIM7_4017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43193404202 ops=21090968 p=12 *)
Lemma bsim_4017_00 : halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_0RG0RE_1RF0RC_---0LG_0LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21090984). vm_cast_no_check (eq_refl (Some true)). Qed.
