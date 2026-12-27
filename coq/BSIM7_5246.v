(* BSIM7_5246.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5246) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93824858022883 ops=27126254 p=12 *)
Lemma bsim_5246_00 : halts (TM_from_str "1RB0LD_0LC0RG_1RE1RD_1LE0RB_1LA1RF_---0RE_1RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27126270). vm_cast_no_check (eq_refl (Some true)). Qed.
