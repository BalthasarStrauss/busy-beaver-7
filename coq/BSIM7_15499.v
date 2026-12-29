(* BSIM7_15499.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15499) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5511802613460 ops=26572346 p=12 *)
Lemma bsim_15499_00 : halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE1RF_0LG0LF_1LG---_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26572362). vm_cast_no_check (eq_refl (Some true)). Qed.
