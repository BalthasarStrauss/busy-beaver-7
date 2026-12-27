(* BSIM7_5169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73590822755226 ops=30983589 p=12 *)
Lemma bsim_5169_00 : halts (TM_from_str "1RB0RF_1RC0RG_1RD0LC_1LE0LC_0RA1LD_---1LA_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30983605). vm_cast_no_check (eq_refl (Some true)). Qed.
