(* BSIM7_12139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119155247497849 ops=27732224 p=12 *)
Lemma bsim_12139_00 : halts (TM_from_str "1RB0LA_1LC---_1LE0RD_1RG1LB_1RE0LF_0LA1LD_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27732240). vm_cast_no_check (eq_refl (Some true)). Qed.
