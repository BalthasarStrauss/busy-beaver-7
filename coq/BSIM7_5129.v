(* BSIM7_5129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2101608141181 ops=25404700 p=6 *)
Lemma bsim_5129_00 : halts (TM_from_str "1RB0LA_1LC0RF_0LE1RD_---0RB_1LA1LC_0RG0RE_1RC1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25404716). vm_cast_no_check (eq_refl (Some true)). Qed.
