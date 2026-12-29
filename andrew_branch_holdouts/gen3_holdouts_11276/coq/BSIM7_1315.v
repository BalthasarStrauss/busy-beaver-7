(* BSIM7_1315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18273971628697734 ops=480745196 p=12 *)
Lemma bsim_1315_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LD_0RD0RF_0RE1RG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 480745212). vm_cast_no_check (eq_refl (Some true)). Qed.
