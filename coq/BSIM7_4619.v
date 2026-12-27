(* BSIM7_4619.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83656199404566 ops=34113024 p=7 *)
Lemma bsim_4619_00 : halts (TM_from_str "1RB0LC_0LA1RD_0LD1LG_0RE1LF_0LF0LD_1LA0RF_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34113040). vm_cast_no_check (eq_refl (Some true)). Qed.
