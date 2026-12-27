(* BSIM7_5483.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5483) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29562219966904 ops=34818672 p=10 *)
Lemma bsim_5483_00 : halts (TM_from_str "1RB0RG_0LC0RF_0LE1LD_1LC0LD_1RA1RF_0RE1RA_---1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34818688). vm_cast_no_check (eq_refl (Some true)). Qed.
