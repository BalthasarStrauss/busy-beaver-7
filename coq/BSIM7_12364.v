(* BSIM7_12364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19154025512672 ops=34488160 p=12 *)
Lemma bsim_12364_00 : halts (TM_from_str "1RB1RF_1RC0LG_0LD1LG_1LE1LD_1LF1LC_1RA0RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34488176). vm_cast_no_check (eq_refl (Some true)). Qed.
