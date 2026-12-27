(* BSIM7_7076.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7076) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49222975580302 ops=38275462 p=12 *)
Lemma bsim_7076_00 : halts (TM_from_str "1RB1RF_1RC0RG_0RD1LD_0LE1LG_1LF---_1RB0LC_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38275478). vm_cast_no_check (eq_refl (Some true)). Qed.
