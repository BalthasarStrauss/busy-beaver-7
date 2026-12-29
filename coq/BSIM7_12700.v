(* BSIM7_12700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47802488556331 ops=30483273 p=12 *)
Lemma bsim_12700_00 : halts (TM_from_str "1RB1LG_1RC0LC_1LC1LD_1LE0LD_1RF0LA_0RF0RE_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30483289). vm_cast_no_check (eq_refl (Some true)). Qed.
