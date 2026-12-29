(* BSIM7_14900.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14900) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45590822934 ops=26105315 p=12 *)
Lemma bsim_14900_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RG1RD_1RE1LD_1LF1LA_1RG1RE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26105331). vm_cast_no_check (eq_refl (Some true)). Qed.
