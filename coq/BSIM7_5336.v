(* BSIM7_5336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193907385822584 ops=34423365 p=12 *)
Lemma bsim_5336_00 : halts (TM_from_str "1RB0LC_0RC0RG_1RD1RF_1LE0LD_1RB0LE_1LA0RE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34423381). vm_cast_no_check (eq_refl (Some true)). Qed.
