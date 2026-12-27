(* BSIM7_4129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=239212668653795 ops=35056961 p=12 *)
Lemma bsim_4129_00 : halts (TM_from_str "1RB1RE_1RC0LD_1RD1RB_0RE0RC_0LF0RG_0LA0RG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35056977). vm_cast_no_check (eq_refl (Some true)). Qed.
