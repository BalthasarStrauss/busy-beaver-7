(* BSIM7_14505.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44482625543749 ops=21275747 p=12 *)
Lemma bsim_14505_00 : halts (TM_from_str "1RB0RE_1LC0LG_---0LD_1LE0LF_1RA1RE_0LA1LB_0LF1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21275763). vm_cast_no_check (eq_refl (Some true)). Qed.
