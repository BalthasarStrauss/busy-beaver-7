(* BSIM7_6444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111588658356392 ops=29449156 p=12 *)
Lemma bsim_6444_00 : halts (TM_from_str "1RB0RE_0RC1RG_1RD1LC_0LE0LD_1RG1RF_1LD---_0RA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29449172). vm_cast_no_check (eq_refl (Some true)). Qed.
