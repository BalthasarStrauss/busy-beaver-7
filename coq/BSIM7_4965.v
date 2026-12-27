(* BSIM7_4965.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4965) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74741851935 ops=32437362 p=12 *)
Lemma bsim_4965_00 : halts (TM_from_str "1RB1LC_1LA0RF_1RD1LC_---1RE_0RD0RB_1LG1LA_0LF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32437378). vm_cast_no_check (eq_refl (Some true)). Qed.
