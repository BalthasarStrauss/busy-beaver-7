(* BSIM7_10735.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=286171260924090 ops=45010106 p=12 *)
Lemma bsim_10735_00 : halts (TM_from_str "1RB1LD_1RC1RG_1RD0RF_1RE0LD_1LA0RA_---1RA_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45010122). vm_cast_no_check (eq_refl (Some true)). Qed.
