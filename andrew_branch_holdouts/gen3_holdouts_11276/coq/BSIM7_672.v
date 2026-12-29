(* BSIM7_672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36143031607 ops=26166416 p=12 *)
Lemma bsim_672_00 : halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_0RE1LD_1LG1LA_0RB1LA_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
