(* BSIM7_6151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=4615913592 ops=93852587 p=12 *)
Lemma bsim_6151_00 : ~ halts (TM_from_str "1RB1RF_0RC0RA_0LD0RG_0RE1LF_1LC1LD_1RA0LF_1RD---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 93852603). vm_cast_no_check (eq_refl (Some false)). Qed.
