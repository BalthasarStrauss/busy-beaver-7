(* BSIM7_9177.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33694948404989 ops=34721065 p=12 *)
Lemma bsim_9177_00 : halts (TM_from_str "1RB0RE_1LC---_0LF0LD_1LE1LC_1RA1RF_0LA1RG_1LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34721081). vm_cast_no_check (eq_refl (Some true)). Qed.
