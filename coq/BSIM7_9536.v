(* BSIM7_9536.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9536) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169286555251053 ops=42645273 p=12 *)
Lemma bsim_9536_00 : halts (TM_from_str "1RB0RC_1LA1RE_1LD0LC_1LA0LD_1RF0RB_0LA1RG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42645289). vm_cast_no_check (eq_refl (Some true)). Qed.
