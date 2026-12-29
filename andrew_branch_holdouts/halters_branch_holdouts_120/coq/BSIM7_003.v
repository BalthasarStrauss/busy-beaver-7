(* BSIM7_003.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153906519663 ops=1507573 p=12 *)
Lemma bsim_003_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0LG1RG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.
