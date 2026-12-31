(* BSIM7_15958.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15958) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67644462672985 ops=20693705 p=12 *)
Lemma bsim_15958_00 : halts (TM_from_str "1RB1LA_1RC0RD_0LA1RE_0LA1LE_0LF1LG_---1LD_1LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20693721). vm_cast_no_check (eq_refl (Some true)). Qed.
