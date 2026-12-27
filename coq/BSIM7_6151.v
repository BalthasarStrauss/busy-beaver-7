(* BSIM7_6151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773946716156 ops=29471585 p=12 *)
Lemma bsim_6151_00 : halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RA_1LC1RF_1RG---_1LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471601). vm_cast_no_check (eq_refl (Some true)). Qed.
