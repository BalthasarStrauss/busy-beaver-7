(* BSIM7_12076.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12076) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=411084114800248 ops=37409451 p=12 *)
Lemma bsim_12076_00 : halts (TM_from_str "1RB0RG_1LC1RE_0LA0LD_1LA0LG_1RF0LD_---0RG_0RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37409467). vm_cast_no_check (eq_refl (Some true)). Qed.
