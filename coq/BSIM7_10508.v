(* BSIM7_10508.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65096812814577 ops=44782262 p=12 *)
Lemma bsim_10508_00 : halts (TM_from_str "1RB0RA_0RC0RA_0LD1LD_1LE0LF_1RB1LC_1LD0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44782278). vm_cast_no_check (eq_refl (Some true)). Qed.
