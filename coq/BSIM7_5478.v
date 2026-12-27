(* BSIM7_5478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=374257462837 ops=34781819 p=4 *)
Lemma bsim_5478_00 : halts (TM_from_str "1RB0RF_0RC0LC_1LD0RE_0LE0RF_1RA0LB_0LE1RG_1LE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 34781835). vm_cast_no_check (eq_refl (Some true)). Qed.
