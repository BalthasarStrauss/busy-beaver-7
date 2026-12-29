(* BSIM7_7698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7663276951947 ops=471469049 p=6 *)
Lemma bsim_7698_00 : halts (TM_from_str "1RB0RE_1LC1LF_1RA1LD_0LB0RD_1RD---_1LG1LE_0LA0LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 471469065). vm_cast_no_check (eq_refl (Some true)). Qed.
