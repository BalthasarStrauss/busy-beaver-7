(* BSIM7_17986.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913981404045 ops=22070082 p=12 *)
Lemma bsim_17986_00 : halts (TM_from_str "1RB---_1LC0RF_1LA1LD_0LE1RG_1RA1LD_0RD1RF_0LG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22070098). vm_cast_no_check (eq_refl (Some true)). Qed.
