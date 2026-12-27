(* BSIM7_2476.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87639828119382 ops=34113024 p=7 *)
Lemma bsim_2476_00 : halts (TM_from_str "1RB0LC_0LA1RD_0LD1LG_0RE1LF_1LD0LF_1LA0RF_0RD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34113040). vm_cast_no_check (eq_refl (Some true)). Qed.
