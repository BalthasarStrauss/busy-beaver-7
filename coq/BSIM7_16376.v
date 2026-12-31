(* BSIM7_16376.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2321637626082 ops=21552809 p=12 *)
Lemma bsim_16376_00 : halts (TM_from_str "1RB---_1LC1RF_1RD1LD_1RE0LC_1LA1RB_0RG0RE_1LG1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21552825). vm_cast_no_check (eq_refl (Some true)). Qed.
