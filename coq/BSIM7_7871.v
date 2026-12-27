(* BSIM7_7871.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27950474306981 ops=32854151 p=12 *)
Lemma bsim_7871_00 : halts (TM_from_str "1RB0RF_1RC0RG_0RD1RF_1LE1RA_0LA0LE_0LD---_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32854167). vm_cast_no_check (eq_refl (Some true)). Qed.
