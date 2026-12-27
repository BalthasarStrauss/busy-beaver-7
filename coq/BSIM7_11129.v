(* BSIM7_11129.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193004960275043 ops=37046485 p=12 *)
Lemma bsim_11129_00 : halts (TM_from_str "1RB0RA_0RC1RD_1LA0RF_1LE1RE_1RG1LF_0RB0LD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37046501). vm_cast_no_check (eq_refl (Some true)). Qed.
