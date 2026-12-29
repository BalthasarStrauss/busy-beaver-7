(* BSIM7_13456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37891609768914 ops=41874142 p=12 *)
Lemma bsim_13456_00 : halts (TM_from_str "1RB0LF_1RC1LE_1RD1RG_0LB1LG_---0LA_1LB1LD_1LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41874158). vm_cast_no_check (eq_refl (Some true)). Qed.
