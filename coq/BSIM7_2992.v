(* BSIM7_2992.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2992) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7398746490532 ops=28554748 p=12 *)
Lemma bsim_2992_00 : halts (TM_from_str "1RB0LC_1LA1LD_1LA0LA_0RF0RE_1RD1RE_1LC0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28554764). vm_cast_no_check (eq_refl (Some true)). Qed.
