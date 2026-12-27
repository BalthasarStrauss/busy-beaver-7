(* BSIM7_9396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16498519877804 ops=42199543 p=8 *)
Lemma bsim_9396_00 : halts (TM_from_str "1RB0LD_0RC1RB_1LD1RE_1LA1LD_0RG1RF_1LB0RE_---1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42199559). vm_cast_no_check (eq_refl (Some true)). Qed.
