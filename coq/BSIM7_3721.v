(* BSIM7_3721.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3721) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35886766955987 ops=27636359 p=10 *)
Lemma bsim_3721_00 : halts (TM_from_str "1RB0RE_1RC0LE_1LD1RF_1LE0LE_1RF0LD_1RA0RG_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27636375). vm_cast_no_check (eq_refl (Some true)). Qed.
