(* BSIM7_12022.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12022) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122444121013 ops=31373278 p=8 *)
Lemma bsim_12022_00 : halts (TM_from_str "1RB0LC_1LA1RG_0LD1LG_1LE0RF_0LF---_1LA1LF_1LA0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31373294). vm_cast_no_check (eq_refl (Some true)). Qed.
