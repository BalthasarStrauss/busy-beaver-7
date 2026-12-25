(* BSIM7_1352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37321836114971 ops=22779442 p=12 *)
Lemma bsim_1352_00 : halts (TM_from_str "1RB---_0RC0RA_1LD1RG_0LE1RB_0LA1LF_1RD0LF_0RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22779458). vm_cast_no_check (eq_refl (Some true)). Qed.
