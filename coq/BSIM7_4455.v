(* BSIM7_4455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139014381143785 ops=27732224 p=12 *)
Lemma bsim_4455_00 : halts (TM_from_str "1RB---_1LC0RD_1LD1LC_1RD0LE_1LB1LF_1RG0LA_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27732240). vm_cast_no_check (eq_refl (Some true)). Qed.
