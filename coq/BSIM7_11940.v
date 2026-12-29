(* BSIM7_11940.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60328417189037 ops=21416120 p=12 *)
Lemma bsim_11940_00 : halts (TM_from_str "1RB1LD_1RC0RF_1LD1RE_1RB1LC_---0LD_1RA1RG_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21416136). vm_cast_no_check (eq_refl (Some true)). Qed.
