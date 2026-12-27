(* BSIM7_9381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127058764615 ops=42136955 p=12 *)
Lemma bsim_9381_00 : halts (TM_from_str "1RB1RF_1LC0RA_1LA1LD_1RE0LC_1LG1LA_---1RD_0RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42136971). vm_cast_no_check (eq_refl (Some true)). Qed.
