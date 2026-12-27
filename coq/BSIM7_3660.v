(* BSIM7_3660.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6281773568378 ops=21852341 p=8 *)
Lemma bsim_3660_00 : halts (TM_from_str "1RB1LC_1LA0LD_1LA0LA_1RE1RD_0RG1RF_1RC0RD_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21852357). vm_cast_no_check (eq_refl (Some true)). Qed.
