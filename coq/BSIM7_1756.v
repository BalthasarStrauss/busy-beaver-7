(* BSIM7_1756.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1756) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6614521787911 ops=25897037 p=8 *)
Lemma bsim_1756_00 : halts (TM_from_str "1RB0RF_1LC1RE_1RD1LD_0LE0LC_0RA1RB_1RG1RD_---0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25897053). vm_cast_no_check (eq_refl (Some true)). Qed.
