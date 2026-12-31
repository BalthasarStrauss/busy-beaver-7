(* BSIM7_18191.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6281765840992 ops=21852341 p=8 *)
Lemma bsim_18191_00 : halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RG1RE_1RC0RF_1RD1RF_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21852357). vm_cast_no_check (eq_refl (Some true)). Qed.
