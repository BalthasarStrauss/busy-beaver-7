(* BSIM7_3628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=307308925955 ops=39844673 p=12 *)
Lemma bsim_3628_00 : halts (TM_from_str "1RB1LE_1RC1RE_1LD0RA_0LA1RD_1LF0LC_---1LG_0LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39844689). vm_cast_no_check (eq_refl (Some true)). Qed.
