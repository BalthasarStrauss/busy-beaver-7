(* BSIM7_1015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6407176104094 ops=37392145 p=12 *)
Lemma bsim_1015_00 : halts (TM_from_str "1RB0LD_1RC0RE_1RD1RG_1LA1LD_0RA1RF_0RA0RD_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37392161). vm_cast_no_check (eq_refl (Some true)). Qed.
