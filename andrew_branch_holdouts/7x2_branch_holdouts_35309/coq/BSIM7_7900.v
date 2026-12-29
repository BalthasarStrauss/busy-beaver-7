(* BSIM7_7900.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7900) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44015155226 ops=827584848 p=12 *)
Lemma bsim_7900_00 : halts (TM_from_str "1RB---_1RC0RG_0LD0RB_0LF0RE_1LC0RF_1RA0LD_0RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 827584864). vm_cast_no_check (eq_refl (Some true)). Qed.
