(* BSIM7_8144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102309578383393 ops=36601935 p=4 *)
Lemma bsim_8144_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LD0RE_1RE1LA_1RB---_1RG1LG_1RA0LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36601951). vm_cast_no_check (eq_refl (Some true)). Qed.
