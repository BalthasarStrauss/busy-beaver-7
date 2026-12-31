(* BSIM7_17871.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82453797864 ops=25035485 p=12 *)
Lemma bsim_17871_00 : halts (TM_from_str "1RB1LD_0RC1RE_1LD0RG_0RB---_1LF0LG_0LA1LE_0LF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25035501). vm_cast_no_check (eq_refl (Some true)). Qed.
