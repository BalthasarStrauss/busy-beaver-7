(* BSIM7_10019.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10019) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571963198235 ops=43740792 p=12 *)
Lemma bsim_10019_00 : halts (TM_from_str "1RB0LB_1LC0RE_1LA1LD_1LC0RA_0RG1RF_0RE0RF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
