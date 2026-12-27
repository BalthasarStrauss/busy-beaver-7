(* BSIM7_7952.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25433557341771 ops=34619036 p=12 *)
Lemma bsim_7952_00 : halts (TM_from_str "1RB0LF_1LC---_1LD0RD_1RA0LE_1LC1RC_0RE1RG_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34619052). vm_cast_no_check (eq_refl (Some true)). Qed.
